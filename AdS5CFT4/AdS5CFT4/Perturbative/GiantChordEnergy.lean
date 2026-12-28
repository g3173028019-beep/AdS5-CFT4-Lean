import AdS5CFT4.Perturbative.GiantChordSolution

/-! The literal angular conjugate charge on the chord is
the integrated derivative of the Nambu–Goto action, at
fixed independent spatial phase rate. Then the rotating
frame Legendre transform is derived with no use of the
weak chain or a postulated central-extension dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Set MeasureTheory

def lagrange(ξ η:ℂ)(T ω:ℝ):ℝ:=
  -T*sqrt (1-ω^2)*‖η-ξ‖
def angularMomentum(ξ η:ℂ)(T ω:ℝ):ℝ:=
  T*ω*‖η-ξ‖/sqrt (1-ω^2)
def rotatingEnergy(ξ η:ℂ)(T ω:ℝ):ℝ:=
  ω*angularMomentum ξ η T ω-lagrange ξ η T ω

def localAction(ξ η:ℂ)(T ω t s:ℝ):ℝ:=
  let V:=fun i=>deriv (fun z=>chordPoint ξ η ω z s i) t
  let U:=fun i=>deriv (fun z=>chordPoint ξ η ω t z i) s;
  -(T*sqrt ((dot V U)^2-(-1+dot V V)*dot U U))

theorem integral_NG_charge {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(E:ξ≠η)
    (T ω t:ℝ)(W:0<1-ω^2):
    (∫s in (0:ℝ)..1,localAction ξ η T ω t s)=lagrange ξ η T ω ∧
    (∫s in (0:ℝ)..1,deriv (fun z=>-density T (cx ξ η s) (cy ξ η s)
      (dx ξ η) (dy ξ η) (deriv (phase ξ η ω) s) z) ω)=angularMomentum ξ η T ω:=by
  constructor
  · rw [show lagrange ξ η T ω=(∫s in (0:ℝ)..1,lagrange ξ η T ω) by simp]
    apply intervalIntegral.integral_congr
    intro s S
    have D:=actual_chord_density X Y T t ω W (by simpa [uIcc_of_le zero_le_one] using S)
    dsimp only at D
    unfold lagrange localAction
    dsimp only
    rw [D];ring
  · rw [show angularMomentum ξ η T ω=(∫s in (0:ℝ)..1,angularMomentum ξ η T ω) by simp]
    apply intervalIntegral.integral_congr
    intro s S
    exact (actual_chord_charge X Y E T ω W (by simpa [uIcc_of_le zero_le_one] using S)).2.deriv

theorem energy_squared(ξ η:ℂ)(T ω:ℝ)(W:0<1-ω^2):
    rotatingEnergy ξ η T ω=T*‖η-ξ‖/sqrt (1-ω^2) ∧
    (rotatingEnergy ξ η T ω)^2=(angularMomentum ξ η T ω)^2+T^2*‖η-ξ‖^2:=by
  have N:√(1-ω^2)≠0:=(sqrt_pos.2 W).ne'
  have S:=Real.sq_sqrt W.le
  have H:rotatingEnergy ξ η T ω=T*‖η-ξ‖/sqrt (1-ω^2):=by
    unfold rotatingEnergy angularMomentum lagrange
    apply (eq_div_iff N).2
    calc
      _=T*‖η-ξ‖*(ω^2+(sqrt (1-ω^2))^2):=by field_simp [N];ring
      _=_:=by rw [S];ring
  refine ⟨H,?_⟩
  rw [H];unfold angularMomentum
  field_simp [N]
  rw [S]
  ring

def fixedOmega(ξ η:ℂ)(T Q:ℝ):ℝ:=Q/sqrt (Q^2+T^2*‖η-ξ‖^2)

theorem fixed_charge {ξ η:ℂ}(E:ξ≠η){T:ℝ}(P:0<T)(Q:ℝ):
    let ω:=fixedOmega ξ η T Q
    0<1-ω^2 ∧ angularMomentum ξ η T ω=Q ∧
      rotatingEnergy ξ η T ω=sqrt (Q^2+T^2*‖η-ξ‖^2):=by
  dsimp only
  let B:=T*‖η-ξ‖
  have Bp:0<B:=mul_pos P (norm_pos_iff.2 (sub_ne_zero.mpr E.symm))
  have R:0<Q^2+B^2:=by positivity
  have S:0<sqrt (Q^2+B^2):=sqrt_pos.2 R
  have O:fixedOmega ξ η T Q=Q/sqrt (Q^2+B^2):=by
    unfold fixedOmega B;congr 2;ring
  have W:1-(fixedOmega ξ η T Q)^2=B^2/(Q^2+B^2):=by
    rw [O,div_pow,Real.sq_sqrt R.le]
    field_simp [R.ne'];ring
  have V:0<1-(fixedOmega ξ η T Q)^2:=by
    rw [W];positivity
  have G:sqrt (1-(fixedOmega ξ η T Q)^2)=B/sqrt (Q^2+B^2):=by
    rw [W,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq Bp.le]
  have C:angularMomentum ξ η T (fixedOmega ξ η T Q)=Q:=by
    calc
      _=B*(Q/sqrt (Q^2+B^2))/(B/sqrt (Q^2+B^2)):=by
        unfold angularMomentum;rw [G,O];unfold B;ring
      _=Q:=by field_simp [S.ne',Bp.ne']
  have H:rotatingEnergy ξ η T (fixedOmega ξ η T Q)=sqrt (Q^2+B^2):=by
    rw [(energy_squared ξ η T _ V).1,G]
    change B/(B/sqrt (Q^2+B^2))=_
    field_simp [S.ne',Bp.ne']
  rw [show Q^2+T^2*‖η-ξ‖^2=Q^2+B^2 by unfold B;ring]
  exact ⟨V,C,H⟩

#print axioms integral_NG_charge
#print axioms energy_squared
#print axioms fixed_charge
end AdS5CFT4.Perturbative.GiantChord
