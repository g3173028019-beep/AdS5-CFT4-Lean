import AdS5CFT4.Moduli.GlobalRNCritical
/-! Full fixed-charge two-turning-temperature classification for
the one-parameter equal-charge spherical RN family, in x=H²/L² and
c=q²/L⁴. These are local canonical heat-capacity branches only,
not an assertion about a dominant phase or mode spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Set Filter
open scoped Topology

def scaledRadius(L H:ℝ):ℝ:=H^2/L^2
def scaledCharge(L a:ℝ):ℝ:=qSq a/L^4
def slopePoly(c x:ℝ):ℝ:=2*x^3-x^2+5*c

theorem physical_slope_polynomial {L H:ℝ}(Lp:0<L)(Hp:0<H)(a:ℝ):
    thermalSlope L H a=L^4/(2*Real.pi*H^6)*slopePoly (scaledCharge L a) (scaledRadius L H):=by
  unfold thermalSlope scaledRadius scaledCharge slopePoly
  field_simp [Lp.ne',Hp.ne',pi_ne_zero] <;>ring

theorem factored_minimum(c x:ℝ):
    slopePoly c x=(x-1/3)^2*(2*x+1/3)+5*(c-1/135):=by
  unfold slopePoly;ring

theorem supercritical_positive {c:ℝ}(h:1/135<c){x:ℝ}(xp:0<x):
    0<slopePoly c x:=by
  rw [factored_minimum]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (by positivity)) (by linarith)

theorem critical_sign {x:ℝ}(xp:0<x):
    0≤slopePoly (1/135) x ∧ (slopePoly (1/135) x=0 ↔ x=1/3):=by
  rw [factored_minimum]
  have h:0<2*x+1/3:=by positivity
  simp only [sub_self,mul_zero,add_zero]
  constructor
  · positivity
  · rw [mul_eq_zero,sq_eq_zero_iff,sub_eq_zero,or_iff_left h.ne']

theorem slope_poly_jet(c x:ℝ):HasDerivAt (slopePoly c) (2*x*(3*x-1)) x:=by
  have J:=(((hasDerivAt_id x).pow 3).const_mul 2).sub ((hasDerivAt_id x).pow 2)
  apply (J.add_const (5*c)).congr_deriv
  norm_num;ring

theorem slope_poly_cont(c:ℝ):Continuous (slopePoly c):=by unfold slopePoly;fun_prop

theorem decreasing_left(c:ℝ):StrictAntiOn (slopePoly c) (Icc 0 (1/3)):=by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (slope_poly_cont c).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(slope_poly_jet c x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hx.1) (by linarith [hx.2])

theorem increasing_right(c:ℝ):StrictMonoOn (slopePoly c) (Ici (1/3)):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (slope_poly_cont c).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(slope_poly_jet c x).deriv]
  change 1/3<x at hx
  have xp:0<x:=by linarith
  exact mul_pos (by positivity) (by linarith [hx])

theorem two_spinodals {c:ℝ}(cp:0<c)(c1:c<1/135):
    ∃s l:ℝ,0<s ∧ s<1/3 ∧ 1/3<l ∧ l<1/2 ∧
      slopePoly c s=0 ∧ slopePoly c l=0 ∧
      ∀x:ℝ,0<x→
        (slopePoly c x=0 ↔ x=s ∨ x=l) ∧
        (slopePoly c x<0 ↔ s<x ∧ x<l) ∧
        (0<slopePoly c x ↔ x<s ∨ l<x):=by
  have P0:0<slopePoly c 0:=by norm_num [slopePoly];positivity
  have P1:slopePoly c (1/3)<0:=by norm_num [slopePoly];linarith
  have P2:0<slopePoly c (1/2):=by norm_num [slopePoly];linarith
  have C:Continuous (slopePoly c):=slope_poly_cont c
  obtain ⟨s,hs,S⟩:=intermediate_value_Icc' (show (0:ℝ)≤1/3 by norm_num) C.continuousOn ⟨P1.le,P0.le⟩
  obtain ⟨l,hl,L⟩:=intermediate_value_Icc (show (1/3:ℝ)≤1/2 by norm_num) C.continuousOn ⟨P1.le,P2.le⟩
  have sp:0<s:=lt_of_le_of_ne hs.1 (by intro h;rw [←h] at S;linarith)
  have s1:s<1/3:=lt_of_le_of_ne hs.2 (by intro h;rw [h] at S;linarith)
  have l1:1/3<l:=lt_of_le_of_ne hl.1 (by intro h;rw [←h] at L;linarith)
  have l2:l<1/2:=lt_of_le_of_ne hl.2 (by intro h;rw [h] at L;linarith)
  refine ⟨s,l,sp,s1,l1,l2,S,L,?_⟩
  intro x xp
  have hl':l∈Ici (1/3):=hl.1
  rcases le_or_gt x (1/3) with xl|xr
  · have hm:x∈Icc (0:ℝ) (1/3):=⟨xp.le,xl⟩
    have AS:StrictAntiOn (slopePoly c) (Icc 0 (1/3)):=decreasing_left c
    constructor
    · constructor
      · intro h
        exact Or.inl (AS.injOn hm hs (h.trans S.symm))
      · rintro (rfl|rfl)
        · exact S
        · linarith
    constructor
    · rw [←S]
      exact (AS.lt_iff_gt hm hs).trans (by simp [show x<l by linarith])
    · rw [←S]
      exact (AS.lt_iff_gt hs hm).trans (by simp [show ¬l<x by linarith])
  · have hm:x∈Ici (1/3):=xr.le
    have MS:StrictMonoOn (slopePoly c) (Ici (1/3)):=increasing_right c
    constructor
    · constructor
      · intro h
        exact Or.inr (MS.injOn hm hl' (h.trans L.symm))
      · rintro (rfl|rfl)
        · linarith
        · exact L
    constructor
    · rw [←L]
      exact (MS.lt_iff_lt hm hl').trans (by simp [show s<x by linarith])
    · rw [←L]
      exact (MS.lt_iff_lt hl' hm).trans (by simp [show ¬x<s by linarith])

theorem spinodal_nonextremal {L H a:ℝ}(Lp:0<L)(Hp:0<H)(h:thermalSlope L H a=0):
    horizonBracket L H a=4/5+12*H^2/(5*L^2) ∧ 0<temperature L H a:=by
  unfold thermalSlope at h
  have E: -1/H^2+2/L^2+5*qSq a/H^6=0:=(div_eq_zero_iff.mp h).resolve_right (by positivity)
  have Q:qSq a/H^4=(1-2*H^2/L^2)/5:=by
    field_simp [Hp.ne',Lp.ne'] at E ⊢
    nlinarith
  have H:horizonBracket L H a=4/5+12*H^2/(5*L^2):=by unfold horizonBracket;rw [Q];ring
  exact ⟨H,by unfold temperature;rw [H];positivity⟩

#print axioms physical_slope_polynomial
#print axioms supercritical_positive
#print axioms two_spinodals
#print axioms spinodal_nonextremal
end AdS5CFT4.Moduli.Global.RN
