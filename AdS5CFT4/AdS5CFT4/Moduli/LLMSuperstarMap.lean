import AdS5CFT4.Moduli.LLMSuperstarField
/-! Actual real two-coordinate map of the open ten-dimensional
patch. The radial Jacobian is nonsingular away from the physical
degeneration surfaces, and its inverse squared coordinates
are determined by the independently measured disk discriminant. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Superstar
open Real

def dPlaneR(q r θ a b:ℝ):ℝ:=
  r/sqrt (F q r)*cos θ*a-sqrt (F q r)*sin θ*b
def dY(r θ a b:ℝ):ℝ:=sin θ*a+r*cos θ*b

theorem F_jet(q r:ℝ):HasDerivAt (F q) (2*r) r:=by
  apply (((hasDerivAt_pow 2 r).const_add 1).add_const q).congr_deriv
  norm_num

theorem actual_jet(q:ℝ)(Q:0≤q){r θ:ℝ→ℝ}{z a b:ℝ}
    (A:HasDerivAt r a z)(B:HasDerivAt θ b z):
    HasDerivAt (fun t=>planeR q (r t) (θ t)) (dPlaneR q (r z) (θ z) a b) z ∧
    HasDerivAt (fun t=>yCoord (r t) (θ t)) (dY (r z) (θ z) a b) z:=by
  have F0:=((F_jet q (r z)).comp z A)
  have G:=F0.sqrt (Fpos Q (r z)).ne'
  constructor
  · apply (G.fun_mul B.cos).congr_deriv
    unfold dPlaneR
    simp only [Function.comp_apply]
    ring
  · apply (A.fun_mul B.sin).congr_deriv
    unfold dY
    ring

theorem radial_pullback{q:ℝ}(Q:0≤q)(r θ a b c d:ℝ):
    dPlaneR q r θ a b*dPlaneR q r θ c d+dY r θ a b*dY r θ c d=
      S q r θ*(a*c/F q r+b*d):=by
  have Fp:=Fpos Q r
  have FF:=sq_sqrt Fp.le
  unfold dPlaneR dY S T
  field_simp [(sqrt_pos.mpr Fp).ne',Fp.ne']
  rw [FF]
  ring_nf
  rw [show cos θ^2=1-sin θ^2 by linarith [sin_sq_add_cos_sq θ]]
  unfold F
  ring

theorem jacobian_det{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    dPlaneR q r θ 1 0*dY r θ 0 1-dPlaneR q r θ 0 1*dY r θ 1 0=
      S q r θ/sqrt (F q r):=by
  have Fp:=Fpos Q r
  unfold dPlaneR dY S T
  simp
  field_simp [(sqrt_pos.mpr Fp).ne']
  rw [sq_sqrt Fp.le]
  rw [show cos θ^2=1-sin θ^2 by linarith [sin_sq_add_cos_sq θ]]
  unfold F
  ring

theorem nonsingular {q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    0<dPlaneR q r θ 1 0*dY r θ 0 1-dPlaneR q r θ 0 1*dY r θ 1 0:=by
  rw [jacobian_det Q P];exact div_pos (Spos Q P θ) (sqrt_pos.mpr (Fpos Q r))

theorem actual_inverse_squared{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    let ρ:=planeR q r θ
    let y:=yCoord r θ
    r^2=(disc (rad q) ρ y+B (rad q) ρ y)/2 ∧
    T θ=(disc (rad q) ρ y-B (rad q) ρ y)/(2*(1+q)):=by
  obtain ⟨Bb,Dd,Aa⟩:=disk_discriminant Q P θ
  dsimp only
  rw [Bb,Dd]
  unfold S
  have E:0<1+q:=by positivity
  constructor <;>field_simp [E.ne'] <;>ring

#print axioms actual_jet
#print axioms radial_pullback
#print axioms nonsingular
#print axioms actual_inverse_squared
end AdS5CFT4.Moduli.LLM.Superstar
