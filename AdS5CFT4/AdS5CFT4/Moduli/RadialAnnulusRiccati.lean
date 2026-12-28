import AdS5CFT4.Moduli.RadialAnnulusVariation
/-! Actual radial logarithmic momentum flow for arbitrary selected
regular solution at nonzero boundary field value. The radial
Hamilton-Jacobi Riccati relation follows from its true second jet,
not an assumed double-trace beta function. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real

def logMomentum {nu q:ℝ}(F:Solution nu q)(s:ℝ):ℝ:=F.d s/F.val s

theorem actual_riccati {nu q:ℝ}(F:Solution nu q){s:ℝ}(hn:F.val s≠0):
    HasDerivAt (logMomentum F) (potential nu q s-(logMomentum F s)^2) s:=by
  apply ((F.second s).div (F.jet s) hn).congr_deriv
  unfold logMomentum
  field_simp [hn] <;>ring

-- Canonical momentum of the ORIGINAL un-subtracted physical field.
-- Radial scaling p_z = L³/z³ * φ′, so z*p_z/(L³/z³ * φ) = 2+Γ.
def canonicalMomentum(L z:ℝ)(V:Profile):ℝ:=L^3/z^3*originalGrad V z

theorem actual_original_momentum_shift {nu q L s:ℝ}(Lp:0<L)(F:Solution nu q)
    (hn:F.val s≠0):
    (exp s)*canonicalMomentum L (exp s) F.toProfile/
      ((L^3/(exp s)^3)*originalField F.toProfile (exp s))=2+logMomentum F s:=by
  unfold canonicalMomentum originalGrad originalField logMomentum
  rw [Real.log_exp]
  field_simp [Lp.ne',Real.exp_ne_zero,hn] <;>ring

theorem actual_original_riccati {nu q:ℝ}(F:Solution nu q){s:ℝ}(hn:F.val s≠0):
    HasDerivAt (fun t=>2+logMomentum F t)
      (potential nu q s-(2+logMomentum F s-2)^2) s:=by
  convert (actual_riccati F hn).const_add 2 using 1
  ring

theorem fixed_points {nu h:ℝ}(np:0≤nu):
    potential nu 0 0-h^2=0 ↔ h=nu ∨ h= -nu:=by
  unfold potential
  simp only [zero_mul,exp_zero,mul_zero,add_zero]
  constructor
  · intro e
    have E:(h-nu)*(h+nu)=0:=by linarith
    rcases mul_eq_zero.mp E with h1|h2
    · left;linarith
    · right;linarith
  · rintro (rfl|rfl) <;>ring

#print axioms actual_riccati
#print axioms actual_original_momentum_shift
#print axioms actual_original_riccati
#print axioms fixed_points
end AdS5CFT4.Moduli.RadialAnnulus
