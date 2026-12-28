import AdS5CFT4.Moduli.D3PartialFreeLadderCore

/-! Actual weighted-to-physical radial jets for the centrifugal wave.
The G-ladder variable is not the measured ten-dimensional φ. This
connects the all-ℓ weighted free reference and the actual original
dimensionless G-equation, with all first and second derivatives
explicit. The full-warp outward continuation is a separate issue. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Filter
open scoped Topology

def exponent(ℓ:ℕ):ℂ:=(ℓ:ℂ)+4
def xPower(ℓ:ℕ)(x:ℝ):ℂ:=(x:ℂ)^(ℓ+4)
def fromG(ℓ:ℕ)(x:ℝ)(g:ℂ):ℂ:=g/xPower ℓ x
def fromSlope(ℓ:ℕ)(x:ℝ)(g v:ℂ):ℂ:=
    (v-exponent ℓ*g/(x:ℂ))/xPower ℓ x
def fromCurv(ℓ:ℕ)(x:ℝ)(g v w:ℂ):ℂ:=
    (w-2*exponent ℓ*v/(x:ℂ)+exponent ℓ*(exponent ℓ+1)*g/(x:ℂ)^2)/xPower ℓ x

theorem xPower_ne (ℓ:ℕ){x:ℝ}(xp:0<x):xPower ℓ x≠0:=by
  have n:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  exact pow_ne_zero _ n

theorem xPower_jet (ℓ:ℕ){x:ℝ}(xp:0<x):
    HasDerivAt (xPower ℓ) (exponent ℓ*xPower ℓ x/(x:ℂ)) x:=by
  have dx:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=by simpa using (hasDerivAt_id x).ofReal_comp
  have H:=dx.fun_pow (ℓ+4)
  apply H.congr_deriv
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  unfold xPower exponent
  push_cast
  rw [show ℓ+4=(ℓ+3)+1 by omega,pow_succ]
  field_simp <;> simp only [pow_add] <;> ring

theorem fromG_jet (ℓ:ℕ){x:ℝ}(xp:0<x)(g:ℝ→ℂ){v:ℂ}(dg:HasDerivAt g v x):
    HasDerivAt (fun y=>fromG ℓ y (g y)) (fromSlope ℓ x (g x) v) x:=by
  have H:=dg.div (xPower_jet ℓ xp) (xPower_ne ℓ xp)
  apply H.congr_deriv
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  unfold fromSlope
  field_simp [xPower_ne ℓ xp,nx] <;>ring

theorem fromSlope_jet (ℓ:ℕ){x:ℝ}(xp:0<x)(g v:ℝ→ℂ){w:ℂ}
    (dg:HasDerivAt g (v x) x)(dv:HasDerivAt v w x):
    HasDerivAt (fun y=>fromSlope ℓ y (g y) (v y)) (fromCurv ℓ x (g x) (v x) w) x:=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  have dx:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 x:=by simpa using (hasDerivAt_id x).ofReal_comp
  have H:=(dv.sub ((dg.const_mul (exponent ℓ)).div dx nx)).div
    (xPower_jet ℓ xp) (xPower_ne ℓ xp)
  apply H.congr_deriv
  unfold fromCurv
  simp only [Pi.sub_apply,Pi.div_apply]
  field_simp [xPower_ne ℓ xp,nx]
  ring

def weightedRes(ℓ:ℕ)(a x:ℝ)(g v w:ℂ):ℂ:=
    w-((2*(ℓ:ℂ)+3)/(x:ℂ))*v+((1+a^4/x^4:ℝ):ℂ)*g

theorem exact_weighted_residual (ℓ:ℕ)(a:ℝ){x:ℝ}(xp:0<x)(g v w:ℂ):
    rhoPartial ℓ a x (fromG ℓ x g) (fromSlope ℓ x g v) (fromCurv ℓ x g v w)=
      (x:ℂ)^2/xPower ℓ x*weightedRes ℓ a x g v w:=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  unfold rhoPartial rhoRes angularEigen fromG fromSlope fromCurv exponent weightedRes
  simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp [xPower_ne ℓ xp,nx]
  ring

theorem actual_free_reference_eq (ℓ:ℕ)(D:FreePair ℓ){x:ℝ}(xp:0<x):
    HasDerivAt (fun t=>fromG ℓ t (D.g t)) (fromSlope ℓ x (D.g x) (D.v x)) x ∧
    HasDerivAt (fun t=>fromSlope ℓ t (D.g t) (D.v t))
      (fromCurv ℓ x (D.g x) (D.v x) (((2*(ℓ:ℂ)+3)/(x:ℂ))*D.v x-D.g x)) x ∧
    rhoPartial ℓ 0 x (fromG ℓ x (D.g x)) (fromSlope ℓ x (D.g x) (D.v x))
      (fromCurv ℓ x (D.g x) (D.v x) (((2*(ℓ:ℂ)+3)/(x:ℂ))*D.v x-D.g x))=0:=by
  refine ⟨fromG_jet ℓ xp _ (D.d x xp),fromSlope_jet ℓ xp _ _ (D.d x xp) (D.dd x xp),?_⟩
  rw [exact_weighted_residual ℓ 0 xp]
  simp [weightedRes]

#print axioms fromSlope_jet
#print axioms exact_weighted_residual
#print axioms actual_free_reference_eq
end AdS5CFT4.Moduli.Absorb.Partial
