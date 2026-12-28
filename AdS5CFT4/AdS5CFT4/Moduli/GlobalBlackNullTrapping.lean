import AdS5CFT4.Moduli.GlobalBlackNullGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual radial effective potential in the verified global black
metric for nonzero internal S5 momentum. Set kappa=ell3²/J5² and
divide by the positive J5². The existence of two exterior critical
points is a precise cubic discriminant inequality, not an inference
from an assumed photon sphere. No assertion of whole-black-hole
dynamical stability. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalBlackNull
open Real Set

def potential (μ κ y:ℝ):ℝ:=lapse μ y*(1+κ/y)
def critPoly (μ κ y:ℝ):ℝ:=y^3-(κ-μ)*y+2*μ*κ
def potentialD (μ κ y:ℝ):ℝ:=critPoly μ κ y/y^3
def criticalD (μ κ y:ℝ):ℝ:=3*y^2-(κ-μ)

theorem potential_jet (μ κ:ℝ){y:ℝ}(yp:0<y):
    HasDerivAt (potential μ κ) (potentialD μ κ y) y:=by
  have H := (lapse_jet μ yp.ne').mul
    (((hasDerivAt_const y κ).div (hasDerivAt_id y) yp.ne').const_add 1)
  apply H.congr_deriv
  unfold potentialD critPoly lapseD lapse
  simp only [Pi.div_apply,id_eq]
  field_simp [yp.ne'] <;>ring

theorem critPoly_jet (μ κ y:ℝ):
    HasDerivAt (critPoly μ κ) (criticalD μ κ y) y:=by
  have H:=(((hasDerivAt_id y).pow 3).fun_sub ((hasDerivAt_id y).const_mul (κ-μ))).add_const (2*μ*κ)
  convert H using 1
  · rfl
  · simp [criticalD]

theorem curvature_at_critical (μ κ:ℝ){y:ℝ}(yp:0<y)(h:critPoly μ κ y=0):
    HasDerivAt (potentialD μ κ) (criticalD μ κ y/y^3) y:=by
  have H:=(critPoly_jet μ κ y).div ((hasDerivAt_id y).pow 3) (pow_ne_zero 3 yp.ne')
  apply H.congr_deriv
  simp only [Pi.pow_apply,id_eq,pow_one,Nat.cast_ofNat,Nat.reduceSub,h,zero_mul,sub_zero]
  field_simp [yp.ne'] <;>ring

/-- Any positive critical point lies strictly outside the ordinary
photon radius y=2μ, hence certainly outside the mass-positive horizon.
This does not confuse the formal second root with an interior one. -/
theorem critical_exterior {μ κ y:ℝ}(mp:0<μ)(kp:0≤κ)(yp:0<y)(h:critPoly μ κ y=0):
    2*μ<y ∧ 0<lapse μ y:=by
  have Y:2*μ<y:=by
    by_contra hh
    have E:critPoly μ κ y=y^3+μ*y+κ*(2*μ-y):=by unfold critPoly;ring
    rw [E] at h
    have P:0<y^3+μ*y+κ*(2*μ-y):=
      add_pos_of_pos_of_nonneg (add_pos (pow_pos yp _) (mul_pos mp yp))
        (mul_nonneg kp (sub_nonneg.mpr (le_of_not_gt hh)))
    exact P.ne' h
  refine ⟨Y,?_⟩
  have H:μ/y < 1/2 := (div_lt_iff₀ yp).mpr (by linarith)
  unfold lapse;linarith

def middle (μ κ:ℝ):ℝ:=sqrt ((κ-μ)/3)

theorem middle_pos {μ κ:ℝ}(h:μ<κ):0<middle μ κ:=
  sqrt_pos.2 (div_pos (sub_pos.mpr h) (by norm_num))

theorem middle_sq {μ κ:ℝ}(h:μ<κ):
    middle μ κ^2=(κ-μ)/3:=by unfold middle;rw [Real.sq_sqrt (by positivity)]

theorem critical_factor {μ κ:ℝ}(h:μ<κ)(y:ℝ):
    critPoly μ κ y=(y-middle μ κ)^2*(y+2*middle μ κ)+
      2*(μ*κ-middle μ κ^3):=by
  have E:=middle_sq h
  unfold critPoly
  linear_combination 3*y*E

/-- Exact discriminant inequality for the two positive extrema. -/
theorem middle_threshold {μ κ:ℝ}(mp:0<μ)(h:μ<κ):
    middle μ κ^3>μ*κ ↔ (κ-μ)^3>27*μ^2*κ^2:=by
  have cp:=middle_pos h
  have kp:=mp.trans h
  have H: (middle μ κ^3)^2=(κ-μ)^3/27:=by
    rw [←pow_mul,show (3:ℕ)*2=2*3 by norm_num,pow_mul,middle_sq h]
    ring
  have A:=sq_lt_sq₀ (mul_nonneg mp.le kp.le) (pow_nonneg cp.le 3)
  constructor
  · intro L
    have E:=A.mpr L
    rw [H,mul_pow] at E
    linarith
  · intro R
    apply A.mp
    rw [H,mul_pow]
    linarith

theorem critical_left_decreasing {μ κ:ℝ}(h:μ<κ):
    StrictAntiOn (critPoly μ κ) (Icc 0 (middle μ κ)):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold critPoly;fun_prop
  · intro y hy
    rw [interior_Icc] at hy
    rw [(critPoly_jet μ κ y).deriv]
    unfold criticalD
    have C:=middle_sq h
    have E:=pow_lt_pow_left₀ hy.2 hy.1.le (show (2:ℕ)≠0 by norm_num)
    linarith

theorem critical_right_increasing {μ κ:ℝ}(h:μ<κ):
    StrictMonoOn (critPoly μ κ) (Ici (middle μ κ)):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · unfold critPoly;fun_prop
  · intro y hy
    rw [interior_Ici] at hy
    rw [(critPoly_jet μ κ y).deriv]
    unfold criticalD
    have C:=middle_sq h
    have E:=pow_lt_pow_left₀ hy (middle_pos h).le (show (2:ℕ)≠0 by norm_num)
    linarith

theorem two_critical_points {μ κ:ℝ}(mp:0<μ)(h:μ<κ)
    (D:(κ-μ)^3>27*μ^2*κ^2):
    ∃ u v:ℝ,0<u ∧ u<middle μ κ ∧ middle μ κ<v ∧
      critPoly μ κ u=0 ∧ critPoly μ κ v=0 ∧
      2*μ<u ∧ 2*μ<v ∧ 0<lapse μ u ∧ 0<lapse μ v ∧
      criticalD μ κ u<0 ∧ 0<criticalD μ κ v ∧
      (∀ y>0,critPoly μ κ y=0 → y=u ∨ y=v):=by
  let c:=middle μ κ
  have cp:0<c:=middle_pos h
  have kp:=mp.trans h
  have C:c^2=(κ-μ)/3:=middle_sq h
  have G:c^3>μ*κ:=(middle_threshold mp h).mpr D
  have P0:0<critPoly μ κ 0:=by simp [critPoly];positivity
  have Pc:critPoly μ κ c<0:=by
    rw [critical_factor h];change (c-c)^2*(c+2*c)+2*(μ*κ-c^3)<0
    simp;linarith
  have P2:0<critPoly μ κ (2*c):=by
    unfold critPoly
    have E:critPoly μ κ (2*c)=2*c^3+2*μ*κ:=by
      unfold critPoly
      linear_combination 6*c*C
    change 0<critPoly μ κ (2*c)
    rw [E];positivity
  have cont:Continuous (critPoly μ κ):=by unfold critPoly;fun_prop
  obtain ⟨u,hu,U⟩:=intermediate_value_Icc' cp.le cont.continuousOn ⟨Pc.le,P0.le⟩
  obtain ⟨v,hv,V⟩:=intermediate_value_Icc (show c≤2*c by linarith) cont.continuousOn ⟨Pc.le,P2.le⟩
  have up:0<u:=lt_of_le_of_ne hu.1 (fun E ↦ P0.ne' (by simpa [←E] using U))
  have uc:u<c:=lt_of_le_of_ne hu.2 (fun E ↦ Pc.ne (by simpa [E] using U))
  have cv:c<v:=lt_of_le_of_ne hv.1 (fun E ↦ Pc.ne (by simpa [←E] using V))
  have vp:=cp.trans cv
  obtain ⟨UE,Uh⟩:=critical_exterior mp kp.le up U
  obtain ⟨VE,Vh⟩:=critical_exterior mp kp.le vp V
  have C1:criticalD μ κ u<0:=by
    unfold criticalD
    linarith [pow_lt_pow_left₀ uc up.le (show (2:ℕ)≠0 by norm_num)]
  have C2:0<criticalD μ κ v:=by
    unfold criticalD
    linarith [pow_lt_pow_left₀ cv cp.le (show (2:ℕ)≠0 by norm_num)]
  refine ⟨u,v,up,uc,cv,U,V,UE,VE,Uh,Vh,C1,C2,?_⟩
  intro y yp Y
  by_cases hy:y≤c
  · exact Or.inl ((critical_left_decreasing h).injOn ⟨yp.le,hy⟩ hu (Y.trans U.symm))
  · exact Or.inr ((critical_right_increasing h).injOn (le_of_not_ge hy) cv.le (Y.trans V.symm))

/-- When the discriminant condition fails there is no simple positive
critical point (or a single degenerate one at equality). -/
theorem no_simple_critical {μ κ y:ℝ}(mp:0<μ)(kp:0≤κ)(yp:0<y)
    (D:(κ-μ)^3≤27*μ^2*κ^2)(h:critPoly μ κ y=0):
    criticalD μ κ y=0:=by
  by_cases H:μ<κ
  · have cp:=middle_pos H
    have G:middle μ κ^3≤μ*κ:=le_of_not_gt fun B↦
      (not_lt_of_ge D) ((middle_threshold mp H).mp B)
    have E:=critical_factor H y
    rw [h] at E
    have Y:(y-middle μ κ)^2=0:=by
      have P:0<y+2*middle μ κ:=by positivity
      nlinarith [mul_nonneg (sq_nonneg (y-middle μ κ)) P.le]
    have C:y=middle μ κ:=sub_eq_zero.mp (sq_eq_zero_iff.mp Y)
    rw [C]
    unfold criticalD
    linarith [middle_sq H]
  · have P:0<y^3-(κ-μ)*y+2*μ*κ:=by
      have T:=mul_nonneg (sub_nonneg.mpr (le_of_not_gt H)) yp.le
      nlinarith [pow_pos yp 3,mul_nonneg mp.le kp]
    exact (P.ne' h).elim

#print axioms potential_jet
#print axioms critical_exterior
#print axioms middle_threshold
#print axioms two_critical_points
#print axioms no_simple_critical
end AdS5CFT4.Moduli.GlobalBlackNull
