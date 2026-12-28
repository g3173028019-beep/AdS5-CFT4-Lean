import AdS5CFT4.Moduli.D3CoulombRRReadout
import AdS5CFT4.Moduli.D3CoulombPolynomialWave

/-! Read the light chiral branch from two calculations on the *same*
10d Coulomb harmonic. Convention: the canonical sphere flux in an
unperturbed radius-L throat is 4L⁴ vol₅; the KK potential in the
LMRS convention is a scalar times *_S dY and its normalized angular
exterior derivative is −k(k+4)bY. The mixed flux checks its true
radial derivative, independently of the angular Casimir. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Real Polynomial
open AdS5CFT4.Protected.KK
open scoped BigOperators Polynomial

def radialB (L C:ℝ)(k:ℕ)(r:ℝ):ℝ:= -C/(4*L^4*k*r^k)
def readB (L : ℝ)(e:TowerFrame)(r:ℝ)(k:ℕ)(f:D3Transverse→ℝ):ℝ:=
  -magSlot e r f 0/(4*L^4*(k:ℝ)*((k:ℝ)+4))

theorem angular_read {L r:ℝ}(hl:0<L)(hr:0<r)(e:TowerFrame)(oe:(rows e).det=1)(C:ℝ)
    {k:ℕ}(hk:0<k)(Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (e 0)):
    readB L e r k (modeWarp C k Y)=radialB L C k r*Y (e 0) :=by
  rw [readB,sphere_slot hr e oe C k Y hy,radialB]
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have nz:(k:ℝ)+4≠0:=by positivity
  field_simp <;> ring

theorem radialB_jet {L r:ℝ}(hl:0<L)(hr:0<r)(C:ℝ){k:ℕ}(hk:0<k):
    HasDerivAt (radialB L C k) (C/(4*L^4*r^(k+1))) r :=by
  cases k with
  | zero=>omega
  | succ k =>
    have nz:4*L^4*((k+1:ℕ):ℝ)*r^(k+1)≠0:=by positivity
    have dp:=((hasDerivAt_id r).pow (k+1)).const_mul (4*L^4*((k+1:ℕ):ℝ))
    have w := (hasDerivAt_const r (-C)).div dp nz
    convert w using 1
    · funext x; rfl
    · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,one_mul,mul_one,zero_mul,zero_sub,neg_mul,neg_neg]
      simp only [Pi.pow_apply,id_eq,pow_succ]
      field_simp <;>ring

theorem mixed_read {L r:ℝ}(hl:0<L)(hr:0<r)(e:TowerFrame)(oe:(rows e).det=1)(C:ℝ)
    {k:ℕ}(hk:0<k)(Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (e 0)){i:Fin 6}(hi:i≠0):
    magSlot e r (modeWarp C k Y) i/(4*L^4) =
      -((-1:ℝ)^i.val)*deriv (radialB L C k) r*fderiv ℝ Y (e 0) (e i) :=by
  rw [mixed_slot hr e oe C k Y hy hi,(radialB_jet hl hr C hk).deriv];ring

theorem actual_light_mode {L r:ℝ}(hl:0<L)(hr:0<r)(e:TowerFrame)(oe:(rows e).det=1)(C:ℝ)
    {k:ℕ}(hk:2≤k)(Y:D3Transverse→ℝ)(hy:DifferentiableAt ℝ Y (e 0)):
    let H:=L^4/r^4
    let u:=C/(L^4*r^k)*Y (e 0)
    let h:=sphereTrace H u
    let b:=readB L e r k (modeWarp C k Y)
    tMode (k:ℝ) h b=0 ∧ sMode (k:ℝ) h b=u/(4*k) ∧
    shiftedAdSTrace H u=(16/15:ℝ)*h :=by
  dsimp only
  have K:0<(k:ℝ):= by exact_mod_cast (by omega :0<k)
  have K2:(k:ℝ)+2≠0:=by positivity
  have hp:0<L^4/r^4:=by positivity
  rw [angular_read hl hr e oe C (by omega) Y hy,(traces hp _).1,(traces hp _).2.2]
  simp only [sMode,tMode,smul_eq_mul,radialB]; refine ⟨?_,?_,?_⟩ <;> field_simp <;>ring

#print axioms mixed_read
#print axioms actual_light_mode
end AdS5CFT4.Moduli.Multipoles.Mode
