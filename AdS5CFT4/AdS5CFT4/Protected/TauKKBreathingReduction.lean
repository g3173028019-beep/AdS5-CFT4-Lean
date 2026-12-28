import AdS5CFT4.Protected.TauKKQuarticCanonical
import AdS5CFT4.Moduli.D3VolumeWarpEH
/-! Nonzero scalar KK angular gradient in the genuine fixed-flux
Einstein-frame breathing metric. Unlike its external kinetic
term, this physical angular term retains the volume warp.
The real direction is the two-component Cayley fluctuation
Re(Y_k),Im(Y_k) times one real amplitude (not two independent
identical real modes). No nonlinear single-mode truncation. -/
noncomputable section
namespace AdS5CFT4.Protected.TauBreathing
open Real Complex Finset MeasureTheory
open AdS5CFT4.Protected.Tau AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open AdS5CFT4.Moduli AdS5CFT4.Moduli.VolumeWarp

def warpMetric(U:ℝ)(g:Metric 5):Metric 5:=fun i j=>Real.exp (10*U/3)*g i j

lemma actual_contract_scale(U:ℝ)(g:Metric 5)(v:Fin 5→ℂ):
 jetPair (warpMetric U g) v=Real.exp (10*U/3)*jetPair g v:=by
 unfold jetPair contract warpMetric
 rw [mul_add]
 simp only [mul_sum]
 apply congrArg₂ (·+·) <;>apply sum_congr rfl <;>intro i _ <;>apply sum_congr rfl <;>intro j _ <;>ring

/-- In a real angular orthonormal frame the original
covariant block metric has five, not six, internal components.
The six-slot ambient tangent norm is used only for contraction. -/
theorem inverse_metric_warp(U L:ℝ)(hL:0<L)(G GI:Metric5)(h: G*GI=1):
 (Matrix.fromBlocks (Real.exp (-10*U/3) • G) (0:Metric5) 0
  ((breathingRadius L U)^2 • (1:Metric5))) *
 (Matrix.fromBlocks (Real.exp (10*U/3) • GI) (0:Metric5) 0
  (((breathingRadius L U)^2)⁻¹ • (1:Metric5)))=1:=by
 have H:0<breathingRadius L U:=by unfold breathingRadius;positivity
 have E:Real.exp (-10*U/3)*Real.exp (10*U/3)=1:=by rw [←Real.exp_add,show -10*U/3+10*U/3=0 by ring,Real.exp_zero]
 simp only [Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,
   Matrix.smul_mul,Matrix.mul_smul,h,one_mul,smul_smul]
 rw [mul_comm (Real.exp (10*U/3)),E,inv_mul_cancel₀ (pow_ne_zero _ H.ne'),one_smul,Matrix.fromBlocks_one]

def P(L G10:ℝ):ℝ:=L^5/(16*π*G10)
def massSq(L U:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(k+4)/L^2*Real.exp (-16*U/3)

def measuredDensity(L G10 U:ℝ)(G:Metric5)(gi:Metric 5)(k:ℕ)(f:ℂ)(v:Fin 5→ℂ):ℝ:=
 reducedQuadratic (warpedProductDensity L U G/(16*π*G10))
   (breathingRadius L U) (warpMetric U gi) k f v

theorem actual_density{L:ℝ}(hL:0<L)(G10 U:ℝ)(G:Metric5)(gi:Metric 5)(n:ℕ)(f:ℂ)(v:Fin 5→ℂ):
 measuredDensity L G10 U G gi (n+1) f v=
 -2*P L G10*Real.sqrt |G.det| *externalAngularNorm (n+1)*
   (jetPair gi v+massSq L U (n+1)*normSq f):=by
 unfold measuredDensity
 rw [actual_reduced_quadratic,actual_volume_density hL,actual_contract_scale]
 have E:Real.exp (-10*U/3)*Real.exp (10*U/3)=1:=by rw [←Real.exp_add,show -10*U/3+10*U/3=0 by ring,Real.exp_zero]
 have F:Real.exp (-10*U/3)/(breathingRadius L U)^2=Real.exp (-16*U/3)/L^2:=by
   unfold breathingRadius
   rw [mul_pow,←Real.exp_natCast_mul]
   simp only [div_eq_mul_inv,mul_inv_rev,←Real.exp_neg]
   have J:Real.exp (-10*U/3)*Real.exp (-((2:ℝ)*U))=Real.exp (-16*U/3):=by rw [←Real.exp_add];ring_nf
   calc _=Real.exp (-10*U/3)*Real.exp (-((2:ℝ)*U))*(L^2)⁻¹:=by push_cast;ring
     _=_:=by rw [J];congr 1 <;>congr 1 <;>ring
 unfold P massSq
 push_cast
 calc _= -2*(L^5/(16*π*G10))*Real.sqrt |G.det| *externalAngularNorm (n+1)*
   ((Real.exp (-10*U/3)*Real.exp (10*U/3))*jetPair gi v+
   (Real.exp (-10*U/3)/(breathingRadius L U)^2)*((n:ℝ)+1)*((n:ℝ)+5)*normSq f):=by ring
   _=_:=by rw [E,F];ring

#print axioms inverse_metric_warp
#print axioms actual_density
end AdS5CFT4.Protected.TauBreathing
