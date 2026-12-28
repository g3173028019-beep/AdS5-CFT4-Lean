import AdS5CFT4.Moduli.D3TwoCenterNullMechanics
/-! Exact radial branch structure of the symmetric two-centre
geometry. q=s²/a² and μ=2C/a⁴. The critical charge threshold
27 follows from factorization of the genuine inverse potential,
not numerical root finding. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter.NullOrbit
open Real Set

def μ(a C:ℝ):ℝ:=2*C/a^4
def q(a s:ℝ):ℝ:=s^2/a^2
def F(m x:ℝ):ℝ:=x*(1+m/(1+x)^2)
def Fd(m x:ℝ):ℝ:=1+m*(1-x)/(1+x)^3
def Fdd(m x:ℝ):ℝ:=2*m*(x-2)/(1+x)^4

theorem actual_midplane_readout {a s:ℝ}(ap:0<a)(sp:0<s)(C:ℝ):
    inversePotential a C 0 s=a^2*F (μ a C) (q a s):=by
  unfold inversePotential H F μ q
  have H:0<a^2+s^2:=by positivity
  simp only [zero_add,zero_sub,neg_sq]
  field_simp [ap.ne',H.ne']
  ring

theorem actual_F_jet(m:ℝ){x:ℝ}(xp:0<x):HasDerivAt (F m) (Fd m x) x:=by
  have D:HasDerivAt (fun x:ℝ=>(1+x)^2) (2*(1+x)) x:=by
    convert (((hasDerivAt_id' x).const_add 1).pow 2) using 1 <;>ring
  unfold F Fd
  apply ((hasDerivAt_id' x).mul (((hasDerivAt_const x m).div D
    (by positivity : (1+x)^2≠0)).const_add 1)).congr_deriv
  simp only [Pi.div_apply]
  field_simp [show 1+x≠0 by positivity]
  ring

theorem actual_Fd_jet(m:ℝ){x:ℝ}(xp:0<x):HasDerivAt (Fd m) (Fdd m x) x:=by
  have D:HasDerivAt (fun x:ℝ=>(1+x)^3) (3*(1+x)^2) x:=by
    convert (((hasDerivAt_id' x).const_add 1).pow 3) using 1 <;>ring
  unfold Fd Fdd
  apply ((((((hasDerivAt_id' x).const_sub 1).const_mul m).div D
    (by positivity : (1+x)^3≠0))).const_add 1).congr_deriv
  field_simp [show 1+x≠0 by positivity]
  ring

def criticalCharge(x:ℝ):ℝ:=(1+x)^3/(x-1)

theorem actual_critical_iff {m x:ℝ}(mp:0<m)(xp:0<x):
    Fd m x=0↔1<x ∧ m=criticalCharge x:=by
  unfold Fd criticalCharge
  have dp:0<(1+x)^3:=by positivity
  constructor
  · intro h
    have N:m*(1-x)= -(1+x)^3:=by
      field_simp [dp.ne'] at h
      linarith
    have A:1<x:=by
      by_contra! h
      have Z:0≤m*(1-x):=mul_nonneg mp.le (sub_nonneg.mpr h)
      linarith
    refine ⟨A,?_⟩
    apply (eq_div_iff (sub_pos.mpr A).ne').mpr
    linear_combination -N
  · rintro ⟨hp,rfl⟩
    field_simp [(sub_pos.mpr hp).ne',dp.ne']
    <;>ring

theorem charge_gap {x:ℝ}(hx:1<x):criticalCharge x-27=(x-2)^2*(x+7)/(x-1):=by
  unfold criticalCharge
  field_simp [(sub_pos.mpr hx).ne']
  ring

theorem minimum_critical_charge {x:ℝ}(hx:1<x):
    27≤criticalCharge x ∧ (criticalCharge x=27↔x=2):=by
  have e:=charge_gap hx
  have X:0<x+7:=by linarith
  have D:0<x-1:=sub_pos.mpr hx
  have Y:0≤(x-2)^2*(x+7)/(x-1):=div_nonneg (mul_nonneg (sq_nonneg _) X.le) D.le
  refine ⟨by linarith,?_⟩
  constructor
  · intro h
    have Z:(x-2)^2*(x+7)=0:=by
      rw [h,sub_self] at e
      exact (div_eq_zero_iff.mp e.symm).resolve_right D.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp Z).resolve_right X.ne'))
  · intro h;subst x;norm_num [criticalCharge]

theorem criticalCharge_jet {x:ℝ}(hx:1<x):
    HasDerivAt criticalCharge (2*(x+1)^2*(x-2)/(x-1)^2) x:=by
  unfold criticalCharge
  apply ((((hasDerivAt_id' x).const_add 1).pow 3).div ((hasDerivAt_id' x).sub_const 1)
    (sub_pos.mpr hx).ne').congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(sub_pos.mpr hx).ne']
  <;>ring

theorem strict_inner_charge:StrictAntiOn criticalCharge (Ioo 1 2):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx; exact (criticalCharge_jet hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(criticalCharge_jet hx.1).deriv]
    have hp:0<x+1:=by linarith [hx.1]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos hp)) (sub_neg.mpr hx.2))
      (sq_pos_of_pos (sub_pos.mpr hx.1))

theorem strict_outer_charge:StrictMonoOn criticalCharge (Ioi 2):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx; exact (criticalCharge_jet (by linarith [show 2<x from hx])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(criticalCharge_jet (by linarith [show 2<x from hx])).deriv]
    have h:2<x:=hx
    have hp:0<x+1:=by linarith
    exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hp)) (sub_pos.mpr h))
      (sq_pos_of_pos (by linarith))

theorem both_critical_branches {m:ℝ}(hm:27<m):
    ∃x y:ℝ,(1<x ∧ x<2) ∧ 2<y ∧ Fd m x=0 ∧ Fd m y=0 ∧
      ∀t>0,Fd m t=0↔t=x∨t=y:=by
  let G:=fun x:ℝ=>(1+x)^3-m*(x-1)
  have co:Continuous G:=by unfold G;fun_prop
  have a:0<G 1:=by norm_num [G]
  have b:G 2<0:=by dsimp [G];linarith
  have p:2<m+2:=by linarith
  have c:0<G (m+2):=by
    dsimp [G]
    nlinarith [sq_nonneg m,pow_pos (show 0<m by linarith) 3]
  obtain ⟨x,hx,hx0⟩:=intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) co.continuousOn ⟨b.le,a.le⟩
  obtain ⟨y,hy,hy0⟩:=intermediate_value_Icc p.le co.continuousOn ⟨b.le,c.le⟩
  have x1:1<x:=lt_of_le_of_ne hx.1 (by intro e;rw [←e] at hx0;linarith)
  have x2:x<2:=lt_of_le_of_ne hx.2 (by intro e;rw [e] at hx0;linarith)
  have y2:2<y:=lt_of_le_of_ne hy.1 (by intro e;rw [←e] at hy0;linarith)
  have CX(t:ℝ)(ht:1<t)(hh:G t=0):m=criticalCharge t:=by
    unfold G at hh
    unfold criticalCharge
    apply (eq_div_iff (sub_pos.mpr ht).ne').mpr
    linarith
  have ex:=CX x x1 hx0
  have ey:=CX y (by linarith) hy0
  have ux:Fd m x=0:=(actual_critical_iff (by linarith) (by linarith)).mpr ⟨x1,ex⟩
  have uy:Fd m y=0:=(actual_critical_iff (by linarith) (by linarith)).mpr ⟨by linarith,ey⟩
  refine ⟨x,y,⟨x1,x2⟩,y2,ux,uy,?_⟩
  intro t ht
  constructor
  · intro Z
    obtain ⟨T,et⟩:=(actual_critical_iff (by linarith) ht).mp Z
    rcases lt_trichotomy t 2 with tt|tt|tt
    · exact Or.inl (strict_inner_charge.injOn ⟨T,tt⟩ ⟨x1,x2⟩ (et.symm.trans ex))
    · exfalso;rw [tt] at et;norm_num [criticalCharge] at et;linarith
    · exact Or.inr (strict_outer_charge.injOn tt y2 (et.symm.trans ey))
  · rintro (rfl|rfl)
    · exact ux
    · exact uy

#print axioms actual_midplane_readout
#print axioms actual_Fd_jet
#print axioms actual_critical_iff
#print axioms minimum_critical_charge
#print axioms both_critical_branches
end AdS5CFT4.Moduli.TwoCenter.NullOrbit
