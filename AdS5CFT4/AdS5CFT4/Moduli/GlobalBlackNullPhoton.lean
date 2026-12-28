import AdS5CFT4.Moduli.GlobalBlackNullCircles

/-! The zero internal-momentum branch, as a direct physical contrast
to the massive (from five dimensions) null trapping caused by S5
angular momentum. The ordinary photon sphere retains its unstable
potential maximum at y=2μ. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalBlackNull
open Real

def photonPotential(μ y:ℝ):ℝ:=lapse μ y/y
def photonD(μ y:ℝ):ℝ:=(2*μ-y)/y^3

theorem photon_jet (μ:ℝ){y:ℝ}(yp:0<y):
    HasDerivAt (photonPotential μ) (photonD μ y) y:=by
  apply ((lapse_jet μ yp.ne').div (hasDerivAt_id y) yp.ne').congr_deriv
  unfold photonD lapseD lapse
  simp only [id_eq,one_mul,mul_one]
  field_simp [yp.ne'] <;>ring

theorem unique_photon_radius {μ y:ℝ}(yp:0<y):
    photonD μ y=0 ↔ y=2*μ := by
  unfold photonD
  rw [div_eq_zero_iff,or_iff_left (pow_ne_zero 3 yp.ne'),sub_eq_zero,eq_comm]

theorem photon_exterior {μ:ℝ}(mp:0<μ):0<lapse μ (2*μ):=by
  unfold lapse
  have H:μ/(2*μ)=1/2:=by field_simp [mp.ne']
  rw [H];linarith

theorem photon_negative_curvature {μ:ℝ}(mp:0<μ):
    HasDerivAt (photonD μ) (-1/(2*μ)^3) (2*μ) ∧ -1/(2*μ)^3<0:=by
  have yp:0<2*μ:=by positivity
  have H:=((hasDerivAt_const (2*μ) (2*μ)).fun_sub (hasDerivAt_id (2*μ))).div
    ((hasDerivAt_id (2*μ)).pow 3) (pow_ne_zero 3 yp.ne')
  refine ⟨?_,div_neg_of_neg_of_pos (by norm_num) (pow_pos yp _)⟩
  apply H.congr_deriv
  simp only [id_eq,sub_self,zero_mul,mul_zero,sub_zero,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub]
  field_simp [mp.ne'] <;>ring

def photonT(μ ℓ y:ℝ):ℝ:=ℓ*sqrt (photonPotential μ y)/lapse μ y
def photonPhi(ℓ y:ℝ):ℝ:=ℓ/y

theorem photon_force {μ y:ℝ}(yp:0<y)(hp:0<lapse μ y)(ell:ℝ):
    circularForce μ y (photonT μ ell y) (photonPhi ell y)=
      -ell^2*photonD μ y/(2*lapse μ y):=by
  have P:0<photonPotential μ y:=div_pos hp yp
  unfold circularForce photonT photonPhi
  simp only [div_pow,mul_pow,Real.sq_sqrt P.le]
  have D : lapseD μ y * y - lapse μ y = 2*μ/y - 1 := by
    unfold lapseD lapse
    field_simp [yp.ne'] <;>ring
  have E : photonD μ y = (lapseD μ y*y-lapse μ y)/y^2 := by
    rw [D]
    unfold photonD
    field_simp [yp.ne'] <;>ring
  rw [E]
  unfold photonPotential
  field_simp [yp.ne',hp.ne'] <;>ring

theorem actual_photon_circle {L μ ell:ℝ}(Lp:0<L)(mp:0<μ)(ep:0<ell):
    let y:=2*μ
    let T:=photonT μ ell y
    let P:=photonPhi ell y
    0<T ∧ actualProductPair L μ y T 0 P 0=0 ∧
      HasDerivAt (fun w ↦ lag μ w T 0 P 0) 0 y:=by
  let y:=2*μ
  have yp:0<y:=by unfold y;positivity
  have hp:0<lapse μ y:=photon_exterior mp
  have Vp:0<photonPotential μ y:=div_pos hp yp
  let T:=photonT μ ell y
  let P:=photonPhi ell y
  have Tp:0<T:=div_pos (mul_pos ep (sqrt_pos.2 Vp)) hp
  have N:lag μ y T 0 P 0=0:=by
    unfold lag T P photonT photonPhi
    simp only [zero_pow,OfNat.ofNat_ne_zero,div_pow,mul_pow,Real.sq_sqrt Vp.le,mul_zero,zero_div,add_zero,zero_add,sub_zero]
    unfold photonPotential
    field_simp [yp.ne',hp.ne'] <;>ring
  have H:=actual_lag Lp yp hp T 0 P 0
  rw [N] at H
  have C:actualProductPair L μ y T 0 P 0=0:=(div_eq_zero_iff.mp H).resolve_right (by positivity)
  have D:=circular_radial_jet μ yp.ne' T P 0
  rw [photon_force yp hp,((unique_photon_radius yp).mpr rfl)] at D
  exact ⟨Tp,C,by simpa using D⟩

#print axioms photon_jet
#print axioms photon_negative_curvature
#print axioms actual_photon_circle
end AdS5CFT4.Moduli.GlobalBlackNull
