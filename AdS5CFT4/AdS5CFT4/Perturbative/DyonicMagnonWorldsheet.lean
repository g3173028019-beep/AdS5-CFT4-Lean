import AdS5CFT4.Perturbative.DyonicMagnonKinematics

/-! # Two-spin soliton: actual derivatives and sphere Euler–Lagrange equation

On R×S³, Z₁=e^{it}(c+i s tanh U), Z₂=s sech U e^{iV}. Unlike a static
additional charge label, the second-plane phase V and its two nonzero
first derivatives enter the equations. They cancel the off-axis terms
precisely through the Lorentz-orthogonality of U and V. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Dyonic
open Real
set_option linter.unusedSimpArgs false

def osc (d e s t u : ℝ) :=s*A d e t*h u
def oscV (d e s k m t u : ℝ) :=s*(k*B d e t*h u-m*A d e t*h u*w u)
def oscA (d e s k m t u : ℝ) :=s*(-k^2*A d e t*h u-2*k*m*B d e t*h u*w u+
    m^2*A d e t*h u*(1-2*h u^2))
theorem osc_jet {T U : ℝ→ℝ} {z k m : ℝ} (D : HasDerivAt T k z) (G : HasDerivAt U m z) (d e s : ℝ) :
    HasDerivAt (fun y=>osc d e s (T y) (U y)) (oscV d e s k m (T z) (U z)) z ∧
    HasDerivAt (fun y=>oscV d e s k m (T y) (U y)) (oscA d e s k m (T z) (U z)) z:=by
  have a:=(A_jet d e _).comp z D;have b:=(B_jet d e _).comp z D
  have t:=(w_jet _).comp z G;have u:=(h_jet _).comp z G
  constructor
  · apply ((a.const_mul s).mul u).congr_deriv;dsimp [Function.comp_apply,oscV];ring
  · apply ((((b.const_mul k).mul u).sub (((a.const_mul m).mul u).mul t)).const_mul s).congr_deriv
    dsimp [Function.comp_apply,oscA]
    linear_combination s*m^2*A d e (T z)*h (U z)*(hw_unit (U z))

def obs (k : Motion) (a b d e t σ : ℝ) :=
  x a b 0 k.c k.s t (U k t σ)+osc d e k.s (V k t σ) (U k t σ)
def obsV (k : Motion) (a b d e j l m t σ : ℝ) :=
  v a b 0 k.c k.s j m t (U k t σ)+oscV d e k.s l m (V k t σ) (U k t σ)
def obsA (k : Motion) (a b d e j l m t σ : ℝ) :=
  acc a b 0 k.c k.s j m t (U k t σ)+oscA d e k.s l m (V k t σ) (U k t σ)

theorem jets (k : Motion) (a b d e t σ : ℝ) :
    HasDerivAt (fun z=>obs k a b d e z σ) (obsV k a b d e 1 (vt k) (ut k) t σ) t ∧
    HasDerivAt (fun z=>obs k a b d e t z) (obsV k a b d e 0 (vs k) (us k) t σ) σ ∧
    HasDerivAt (fun z=>obsV k a b d e 1 (vt k) (ut k) z σ) (obsA k a b d e 1 (vt k) (ut k) t σ) t ∧
    HasDerivAt (fun z=>obsV k a b d e 0 (vs k) (us k) t z) (obsA k a b d e 0 (vs k) (us k) t σ) σ:=by
  obtain ⟨N,M,P,Q⟩:=velocity_jets k t σ
  obtain ⟨F,G⟩:=osc_jet P N d e k.s
  obtain ⟨H,I⟩:=osc_jet Q M d e k.s
  exact ⟨(xjet (hasDerivAt_id t) N a b 0 k.c k.s).add F,(xjet (hasDerivAt_const σ t) M a b 0 k.c k.s).add H,
   (vjet (hasDerivAt_id t) N a b 0 k.c k.s).add G,(vjet (hasDerivAt_const σ t) M a b 0 k.c k.s).add I⟩

theorem wave (k : Motion) (a b d e t σ : ℝ) :
    deriv (deriv (fun z=>obs k a b d e z σ)) t-deriv (deriv (fun z=>obs k a b d e t z)) σ=
      -(1-2*k.r^2*h (U k t σ)^2)*obs k a b d e t σ:=by
  have T : deriv (fun z=>obs k a b d e z σ)=fun u=>obsV k a b d e 1 (vt k) (ut k) u σ:=funext fun u=>(jets k a b d e u σ).1.deriv
  have S : deriv (fun z=>obs k a b d e t z)=fun u=>obsV k a b d e 0 (vs k) (us k) t u:=funext fun u=>(jets k a b d e t u).2.1.deriv
  rw [T,S,(jets k a b d e t σ).2.2.1.deriv,(jets k a b d e t σ).2.2.2.deriv]
  let z:=U k t σ;let y:=V k t σ
  calc _= -(k.c*A a b t+k.s*B a b t*w z)-2*(k.s*ut k)*A a b t*h z^2+
        k.s*(ut k^2-us k^2)*(-2*B a b t*h z^2*w z)+
        k.s*(-(vt k^2-vs k^2)*A d e y*h z-2*(ut k*vt k-us k*vs k)*B d e y*h z*w z+
          (ut k^2-us k^2)*A d e y*h z*(1-2*h z^2)):=by dsimp [z,y,obsA,acc,oscA];ring
       _=_:=by
         obtain ⟨F,G,H,K⟩:=invariants k
         rw [F,G,H,K];change _= -(1-2*k.r^2*h z^2)*(x a b 0 k.c k.s t z+osc d e k.s y z)
         unfold x osc;linear_combination -(k.s*A d e y*h z)*k.internal
end AdS5CFT4.Perturbative.GiantMagnon.Dyonic
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Dyonic.wave
