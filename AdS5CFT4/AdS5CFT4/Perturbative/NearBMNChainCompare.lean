import AdS5CFT4.Perturbative.NearBMNTreeMatrix
import AdS5CFT4.Perturbative.NearBMNChainRapidities
/-! # Independent near-BMN spin-chain/worldsheet exchange comparison.
The common scalar dressing phase cancels exactly in the selected
(A^B+B^B)/(2 A^B) ratio of the asymptotic Beisert matrix, with the
permutation convention of Klose et al. (6.9),(6.15). On p>q>0
derive the literal small-κ limit rather than using Eq.(6.19).
It reproduces the exchange coefficient from the actual quartic
worldsheet scattering T; no equality of undetermined scalar phases.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Real Complex Filter
open scoped Topology
open AdS5CFT4.Perturbative.GiantMagnon.Fluct (omega omega_pos omega_sq)

def X0 (p : ℝ) : ℂ := rapid0 p

theorem X0_ne {p : ℝ} (P : 0<p) : X0 p≠0 := by
  unfold X0
  exact_mod_cast (show rapid0 p≠0 by have H:=rapid0_gt_one P;linarith)

theorem reciprocal_mass {p : ℝ} (P : 0<p) :
    1-1/(X0 p)^2=2/(1+(omega p:ℂ)) := by
  have J:0<(1+omega p):=by positivity [omega_pos p]
  have A:(p:ℂ)≠0:=by exact_mod_cast P.ne'
  have B:(1+(omega p:ℂ))≠0:=by exact_mod_cast J.ne'
  have S:(omega p:ℂ)^2=1+(p:ℂ)^2:=by exact_mod_cast omega_sq p
  unfold X0 rapid0
  push_cast
  field_simp [A,B]
  linear_combination S

theorem rapid_denominator {p q : ℝ} (P : 0<p) (Q : 0<q) :
    (1-1/(X0 p*X0 q))*(X0 q-X0 p)=2*(realFlux p q:ℂ)/((p:ℂ)*q) := by
  have P1:0<1+omega p:=by positivity [omega_pos p]
  have Q1:0<1+omega q:=by positivity [omega_pos q]
  have Pm:p^2/(1+omega p)=omega p-1 := by
    field_simp [P1.ne']
    nlinarith [omega_sq p]
  have Qm:q^2/(1+omega q)=omega q-1 := by
    field_simp [Q1.ne']
    nlinarith [omega_sq q]
  have D : (1-1/(rapid0 p*rapid0 q))*(rapid0 q-rapid0 p)=2*realFlux p q/(p*q) := by
    calc
      _=(p*(1+omega q)-q*(1+omega p)-q*(p^2/(1+omega p))+p*(q^2/(1+omega q)))/(p*q) := by
        unfold rapid0
        field_simp [P.ne',Q.ne',P1.ne',Q1.ne'] <;>ring
      _=_ := by rw [Pm,Qm];unfold realFlux;ring
  unfold X0
  exact_mod_cast D

def exNum (p q κ : ℝ) : ℂ :=
  1-xm p κ/(xp p κ*xp q κ*xm q κ)
def exDen (p q κ : ℝ) : ℂ :=
  (1-1/(xp p κ*xp q κ))*(xp q κ-xm p κ)
def exactExchange (p q κ : ℝ) : ℂ :=
  ratio (xp p κ) (xm p κ) (xp q κ) (xm q κ)

theorem numerator_limit {p q : ℝ} (P : 0<p) (Q : 0<q) :
    Tendsto (exNum p q) (𝓝 0) (𝓝 (1-1/(X0 q)^2)) := by
  have A:=xp_limit P.ne'
  have B:=xm_limit P.ne'
  have C:=xp_limit Q.ne'
  have D:=xm_limit Q.ne'
  have T:((rapid0 p:ℂ)*(rapid0 q:ℂ)*(rapid0 q:ℂ))≠0:=
    mul_ne_zero (mul_ne_zero (X0_ne P) (X0_ne Q)) (X0_ne Q)
  have H:=(tendsto_const_nhds (x:=(1:ℂ))).sub (B.div ((A.mul C).mul D) T)
  have E:1-(rapid0 p:ℂ)/((rapid0 p:ℂ)*(rapid0 q:ℂ)*(rapid0 q:ℂ))=1-1/(X0 q)^2 := by
    unfold X0
    field_simp [show (rapid0 p:ℂ)≠0 from X0_ne P,show (rapid0 q:ℂ)≠0 from X0_ne Q] <;>ring
  rw [←E]
  exact H
theorem denominator_limit {p q : ℝ} (P : 0<p) (Q : 0<q) :
    Tendsto (exDen p q) (𝓝 0) (𝓝 (2*(realFlux p q:ℂ)/((p:ℂ)*q))) := by
  have A:=xp_limit P.ne'
  have C:=xp_limit Q.ne'
  have B:=xm_limit P.ne'
  have H:=((tendsto_const_nhds (x:=(1:ℂ))).sub
    ((tendsto_const_nhds (x:=(1:ℂ))).div (A.mul C) (mul_ne_zero (X0_ne P) (X0_ne Q)))).mul (C.sub B)
  rw [←rapid_denominator P Q]
  exact H

theorem actual_exchange_limit {p q : ℝ} (Q : 0<q) (H : q<p) :
    Tendsto (fun κ:ℝ=>exactExchange p q κ/(κ:ℂ)) (𝓝[>] 0) (𝓝 (I*exchangeT p q)) := by
  have P:0<p:=Q.trans H
  have D:(realFlux p q:ℂ)≠0:=by exact_mod_cast (flux_positive H).ne'
  have PN:(p:ℂ)≠0:=by exact_mod_cast P.ne'
  have QN:(q:ℂ)≠0:=by exact_mod_cast Q.ne'
  have Z:2*(realFlux p q:ℂ)/((p:ℂ)*q)≠0:=div_ne_zero (mul_ne_zero (by norm_num) D) (mul_ne_zero PN QN)
  have E0:Tendsto (fun κ=>(omega (scale q κ):ℂ)) (𝓝 0) (𝓝 (omega q:ℂ)) :=
    tendsto_ofReal_iff.mpr (energy_limit q)
  have F:=((E0.const_add 1).const_mul I).mul ((numerator_limit P Q).div (denominator_limit P Q) Z)
  have V : I*(1+(omega q:ℂ))*((1-1/(X0 q)^2)/(2*(realFlux p q:ℂ)/((p:ℂ)*q)))=
      I*exchangeT p q := by
    rw [reciprocal_mass Q]
    unfold exchangeT
    have E:(1+(omega q:ℂ))≠0:=by exact_mod_cast (show 0<1+omega q by positivity [omega_pos q]).ne'
    field_simp [D,PN,QN,E] <;>ring
  rw [←V]
  apply (F.mono_left nhdsWithin_le_nhds).congr'
  have A:= (xp_limit P.ne').eventually_ne (show (rapid0 p:ℂ)≠0 from X0_ne P)
  have C:= (xp_limit Q.ne').eventually_ne (show (rapid0 q:ℂ)≠0 from X0_ne Q)
  have B:= (xm_limit Q.ne').eventually_ne (show (rapid0 q:ℂ)≠0 from X0_ne Q)
  have S:= (scale_limit q).eventually_ne Q.ne'
  have W:= (denominator_limit P Q).eventually_ne Z
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds A,eventually_nhdsWithin_of_eventually_nhds B,
    eventually_nhdsWithin_of_eventually_nhds C,eventually_nhdsWithin_of_eventually_nhds S,
    eventually_nhdsWithin_of_eventually_nhds W,self_mem_nhdsWithin] with κ HA HB HC HS HW HK
  have K:κ≠0 := (Set.mem_Ioi.mp HK : 0<κ).ne'
  have KC:(κ:ℂ)≠0:=by exact_mod_cast K
  change (1-1/(xp p κ*xp q κ))*(xp q κ-xm p κ)≠0 at HW
  rcases mul_ne_zero_iff.mp HW with ⟨HX,HY⟩
  change I*(1+(omega (scale q κ):ℂ))*(exNum p q κ/exDen p q κ)=exactExchange p q κ/(κ:ℂ)
  unfold exactExchange exNum exDen
  rw [ratio_factor _ _ _ _ HA HC HB HX HY,actual_rapidity_jump q κ HS]
  calc
    _=(I*(1+(omega (scale q κ):ℂ))*
      ((1-xm p κ/(xp p κ*xp q κ*xm q κ))/((1-1/(xp p κ*xp q κ))*(xp q κ-xm p κ))))*(κ:ℂ)/(κ:ℂ) :=
      (mul_div_cancel_right₀ _ KC).symm
    _=_ := by ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_exchange_limit
