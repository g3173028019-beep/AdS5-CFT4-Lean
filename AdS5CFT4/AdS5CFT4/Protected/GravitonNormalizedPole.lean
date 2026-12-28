import AdS5CFT4.Protected.GravitonMetricVariation
import AdS5CFT4.Protected.GravitonMellinPole
import AdS5CFT4.Protected.GravitonStressDictionary
import AdS5CFT4.Protected.EinsteinShearExchange
/-! # The absolute unit-external spin-two residue and C_T
The action's 1/2, true Einstein source, measured BF scalar two-point,
and the independent stress two-point response fix the residue. Relating
C_T to the microscopic CFT remains a stated dictionary calibration; the
result does not use a finite-SU(N) tree-level bulk shift. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Set Filter MeasureTheory Contact Four Mellin VectorExchange
open scoped Topology
def unitFactor (L G:ℝ):=(1/2:ℝ)*(8*π*G/L^3)*BF.normC^4/(BF.normC^2)
def unitPole (L G s t:ℝ):=unitFactor L G*stripped s t
def CTkin (L G C:ℝ):=16*π*G/L^3=80/(π^2*C)
theorem from_independent_CT {L G C:ℝ} (hl:0<L) (hg:0<G) (x y:ℝ) (h:0<x^2+y^2)
    (dict:Tendsto (fun z=>AdS5CFT4.Gauge.DirectStress.normalGenerating L G z x y) (𝓝[>] 0)
      (𝓝 (∫ p:ℝ×ℝ,AdS5CFT4.Gauge.TT.stressKernel C (AdS5CFT4.Gauge.ShearPlane.position x y p) 1 2 1 2))):
    CTkin L G C:=EinsteinShear.kinetic_CT hl hg x y h dict
lemma factor_CT (L G C:ℝ) (hc:CTkin L G C):unitFactor L G=5/(π^6*C):=by
  have A:unitFactor L G=(16*π*G/L^3)*(1/(16*π^4)):=by unfold unitFactor BF.normC;field_simp [pi_ne_zero] <;> ring
  rw [A,hc];simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
theorem normalized_transform {s t:ℝ} (hs:1<s) (ht:0<t) (h:s+t<2) (L G:ℝ):
    (∫ uv,extWeight s t uv*(unitFactor L G*amplitude uv.1 uv.2) ∂pairs)=unitPole L G s t*gamma6 s t:=by
  have E (uv:Pair):extWeight s t uv*(unitFactor L G*amplitude uv.1 uv.2)=unitFactor L G*(extWeight s t uv*amplitude uv.1 uv.2):=by ring
  simp_rw [E,integral_const_mul,exchange_pole hs ht h];unfold unitPole;ring
theorem unit_residue (L G C t:ℝ) (hc:CTkin L G C):
    Tendsto (fun s=>(s-1)*unitPole L G s t) (𝓝[>] 1) (𝓝 (40/(3*π^4*C)*(1-3*t+3*t^2))):=by
  have T:=(pole_residue t).const_mul (unitFactor L G)
  have E:unitFactor L G*spinResidue t=40/(3*π^4*C)*(1-3*t+3*t^2):=by rw [factor_CT L G C hc];unfold spinResidue;simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];field_simp [pi_ne_zero] <;> ring
  rw [E] at T;apply T.congr;intro s;unfold unitPole;ring
def wardUnitSquared (C:ℝ):=(-(4*BF.normC)/(3*π^2)/BF.normC)^2/C
theorem unit_OPE_residue (L G C t:ℝ) (hc:CTkin L G C):
    Tendsto (fun s=>(s-1)*unitPole L G s t) (𝓝[>] 1)
      (𝓝 ((15/2:ℝ)*wardUnitSquared C*(1-3*t+3*t^2))):=by
  have H:=unit_residue L G C t hc
  have E:40/(3*π^4*C)=(15/2:ℝ)*wardUnitSquared C:=by unfold wardUnitSquared BF.normC;simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];field_simp [pi_ne_zero] <;> ring
  rwa [←E]
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.normalized_transform
#print axioms AdS5CFT4.Protected.Witten.Graviton.unit_OPE_residue
