import AdS5CFT4.Protected.TauKKBreathingReduction
import AdS5CFT4.Moduli.D3VolumeWarpPotential
/-! Real canonically normalized KK field along a real direction
in the two real axion-dilaton tangent components. The breathing
normalization is fixed by the independent genuine 5d Einstein
reduction. The derivative of the actual U-dependent KK mass is
the potential vertex g A² B/2. -/
noncomputable section
namespace AdS5CFT4.Protected.TauBreathing
open Real Complex AdS5CFT4.Moduli AdS5CFT4.Moduli.VolumeWarp
open AdS5CFT4.Protected.Tau AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Protected.KK.ThreeForm.TauQuartic

def realScale(L G10:ℝ)(k:ℕ):ℝ:=(Real.sqrt (4*P L G10*externalAngularNorm k))⁻¹
lemma positiveP{L G10:ℝ}(hL:0<L)(hG:0<G10):0<P L G10:=by unfold P;positivity
lemma realScale_sq{L G10:ℝ}(hL:0<L)(hG:0<G10)(k:ℕ):
 realScale L G10 k ^ 2=(4*P L G10*externalAngularNorm k)⁻¹:=by
 unfold realScale
 rw [inv_pow,Real.sq_sqrt (mul_nonneg (by positivity [positiveP hL hG]) (norm_pos k).le)]

lemma real_jet(g:Metric 5)(v:Fin 5→ℝ):
 jetPair g (fun i=>(v i:ℂ))=contract g v v:=by
 unfold jetPair reJet imJet contract
 simp

theorem actual_real_canonical{L G10:ℝ}(hL:0<L)(hG:0<G10)(U:ℝ)(G:Metric5)(gi:Metric 5)
 (n:ℕ)(A:ℝ)(v:Fin 5→ℝ):
 measuredDensity L G10 U G gi (n+1) ((realScale L G10 (n+1)*A:ℝ):ℂ)
 (fun i=>((realScale L G10 (n+1)*v i:ℝ):ℂ))=
 -(Real.sqrt |G.det|)*(contract gi v v+massSq L U (n+1)*A^2)/2:=by
 rw [actual_density hL]
 push_cast
 rw [pair_scaled,real_jet,normSq_mul,normSq_ofReal,normSq_ofReal]
 calc _= -2*P L G10*Real.sqrt |G.det| *externalAngularNorm (n+1)*realScale L G10 (n+1)^2*
     (contract gi v v+massSq L U (n+1)*A^2):=by ring
   _=_:=by
     rw [realScale_sq hL hG]
     field_simp [(positiveP hL hG).ne',(norm_pos (n+1)).ne']
     ring

def breathingScale(G5:ℝ):ℝ:=Real.sqrt (16*π*G5)/canonicalScale
lemma breathingScale_sq{G5:ℝ}(hG:0<G5):
 breathingScale G5^2=16*π*G5/(80/3):=by
 unfold breathingScale
 rw [div_pow,canonicalScale_sq,Real.sq_sqrt (by positivity)]

theorem actual_canonical_breathing_kinetic{G5:ℝ}(hG:0<G5)(v:ℝ):
 -(canonicalScale^2)/(32*π*G5)*(breathingScale G5*v)^2= -v^2/2:=by
 rw [mul_pow,canonicalScale_sq,breathingScale_sq hG]
 field_simp [Real.pi_ne_zero,hG.ne'] <;>ring

def baseMass(L:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(k+4)/L^2
def cubic(L G5:ℝ)(k:ℕ):ℝ:= -(16/3)*baseMass L k*breathingScale G5

theorem actual_mass_jet(L G5:ℝ)(k:ℕ):
 HasDerivAt (fun B:ℝ=>massSq L (breathingScale G5*B) k) (cubic L G5 k) 0:=by
 have T:=(((hasDerivAt_id' (0:ℝ)).const_mul (breathingScale G5)).const_mul (-16:ℝ)).div_const 3
 have H:=T.exp.const_mul (baseMass L k)
 convert H using 1
 · funext B;unfold massSq baseMass;congr 1
 · unfold cubic
   norm_num
   ring

theorem actual_cubic_jet(L G5:ℝ)(k:ℕ)(A:ℝ):
 HasDerivAt (fun B:ℝ=>massSq L (breathingScale G5*B) k*A^2/2)
  (cubic L G5 k*A^2/2) 0:=((actual_mass_jet L G5 k).mul_const (A^2)).div_const 2

theorem zero_mode_no_cubic(L G5:ℝ):
 cubic L G5 0=0∧∀U:ℝ,massSq L U 0=0:=by
 constructor
 · simp [cubic,baseMass]
 · intro U;simp [massSq]

#print axioms actual_real_canonical
#print axioms actual_canonical_breathing_kinetic
#print axioms actual_cubic_jet
end AdS5CFT4.Protected.TauBreathing
